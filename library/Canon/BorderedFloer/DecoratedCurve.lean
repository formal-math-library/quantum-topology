/-
Decorated immersed curves in the punctured torus and their type D structures.
-/
import Canon.BorderedFloer.TypeD
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# Decorated curves in the punctured torus

The punctured torus is the quotient of `ℝ × ℝ` without the lattice `ℤ × ℤ` by the translations of
the lattice.  A closed curve in it is given by a lift `γ : ℝ → ℝ × ℝ` that avoids the lattice and
moves by a lattice vector under `t ↦ t + 1`.  The curve `α` is the image of the vertical axis and
`β` that of the horizontal axis; the puncture, at their meeting point, is thought of as moved
slightly into the upper right corner of the square, as in Hanselman, Rasmussen and Watson.

## Main definitions

* `BorderedFloer.IsClosedCurve`, `BorderedFloer.IsFreelyHomotopic`: curves and free homotopy.
* `BorderedFloer.DecoratedCurve`: immersed curves with a local system.
* `BorderedFloer.DecoratedCurve.IsEquivalent`: regular homotopy, isomorphism of local systems,
  direct sums on one curve and unwinding of periodic curves.
* `BorderedFloer.DecoratedCurve.IsPulledTight`: curves in minimal position.
* `BorderedFloer.IsReducedCollection`: collections in which no curve is periodic and none is
  repeated.
* `BorderedFloer.IsTorusChange`: changes of parametrisation of the torus.
* `BorderedFloer.IsTypeDOfCurves`: the type D structure of a collection in a parametrisation.
-/

open scoped ContDiff

noncomputable section

namespace BorderedFloer

/-- The lattice point `(i, j)` of the plane. -/
def latticePoint (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

/-- The lift to the plane of a closed curve in the punctured torus: a continuous map that avoids
the lattice and moves by a fixed lattice vector over each period. It covers a continuous map of the
circle into the punctured torus (`BorderedFloer.PuncturedTorus.isClosedCurve_iff_circleMap`), and
every such map has a lift (`BorderedFloer.PuncturedTorus.exists_isClosedCurve_circleMap`), unique up
to a lattice vector (`BorderedFloer.PuncturedTorus.exists_latticePoint_of_toTorus_eq`).

See more: hrw-bordered-floer-homology p.3 ; hrw-bordered-floer-homology p.15
Convention: the puncture is the image of the lattice, the circle is `ℝ / ℤ`; lifts that differ by a lattice vector give the same curve. -/
def IsClosedCurve (γ : ℝ → ℝ × ℝ) : Prop :=
  Continuous γ ∧ (∃ p, ∀ t, γ (t + 1) = γ t + latticePoint p) ∧ ∀ t p, γ t ≠ latticePoint p

/-- The closed curves with the lifts `γ` and `γ'` are freely homotopic in the punctured torus: a
homotopy of lifts joins them through maps that avoid every lattice point, that is every lift of
the puncture, and move by a lattice vector over each period. So the maps of the circle into the
punctured torus are homotopic (`BorderedFloer.PuncturedTorus.isFreelyHomotopic_iff_circleMap`).

See more: hrw-bordered-floer-homology p.4
Convention: the lift of the final curve may differ from `γ'` by a lattice vector. -/
def IsFreelyHomotopic (γ γ' : ℝ → ℝ × ℝ) : Prop :=
  ∃ (F : ℝ → ℝ → ℝ × ℝ) (p : ℤ × ℤ), Continuous (Function.uncurry F) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, (∃ q, ∀ t, F u (t + 1) = F u t + latticePoint q) ∧
      ∀ t q, F u t ≠ latticePoint q) ∧
    F 0 = γ ∧ ∀ t, F 1 t = γ' t + latticePoint p

/-- An immersed closed curve: the lift is smooth with velocity nowhere zero. -/
def IsImmersedCurve (γ : ℝ → ℝ × ℝ) : Prop :=
  IsClosedCurve γ ∧ ContDiff ℝ ∞ γ ∧ ∀ t, deriv γ t ≠ 0

/-- The closed curves with the lifts `γ` and `γ'` are regularly homotopic in the punctured torus:
homotopic through immersed curves, with velocities depending continuously on both variables. The
maps of the circle are then homotopic through immersions into the punctured torus, and conversely
(`BorderedFloer.PuncturedTorus.isRegularlyHomotopic_iff_circleMap`).

See more: hrw-bordered-floer-homology p.4
Convention: the parametrisations are respected, orientation included. -/
def IsRegularlyHomotopic (γ γ' : ℝ → ℝ × ℝ) : Prop :=
  ∃ (F : ℝ → ℝ → ℝ × ℝ) (p : ℤ × ℤ), Continuous (Function.uncurry F) ∧
    Continuous (fun x : ℝ × ℝ => deriv (F x.1) x.2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, IsImmersedCurve (F u)) ∧
    F 0 = γ ∧ ∀ t, F 1 t = γ' t + latticePoint p

/-- The pairs of different parameters in one period at which the curve meets itself. -/
def selfIntersections (γ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 < 1 ∧ ∃ p, γ x.1 = γ x.2 + latticePoint p}

/-- A decorated curve: an immersed closed curve in the punctured torus together with a local
system, a nonzero finite-dimensional vector space over `F₂` with an automorphism.  Every immersion
of the circle with every local system is one
(`BorderedFloer.DecoratedCurve.exists_of_circleImmersion`).  The curve is given by a lift to the
plane, which covers a single immersion
(`BorderedFloer.DecoratedCurve.existsUnique_circleImmersion`); regular homotopy and isomorphism of
local systems are the relation `DecoratedCurve.IsEquivalent` of collections of such curves, which
compares reduced collections component by component (`BorderedFloer.isEquivalent_iff_exists_equiv`).

See more: hrw-bordered-floer-homology p.4 ; hrw-bordered-floer-homology p.51
Convention: the local system is `F₂ⁿ` with `n > 0` and an invertible matrix acting on column vectors, the transport once around the curve in the direction of its parameter. -/
structure DecoratedCurve where
  /-- A lift of the curve. -/
  curve : ℝ → ℝ × ℝ
  /-- The dimension of the local system. -/
  rank : ℕ
  /-- The automorphism of the local system. -/
  monodromy : GL (Fin rank) (ZMod 2)
  /-- The local system is not zero. -/
  rank_pos : 0 < rank
  /-- The curve is immersed. -/
  isImmersed : IsImmersedCurve curve

/-- The decorated curve is pulled tight: its curve is not null-homotopic and has the fewest
self-intersections, counted as pairs of parameters with equal images, among the immersed curves
homotopic to it. -/
def DecoratedCurve.IsPulledTight (c : DecoratedCurve) : Prop :=
  (∀ x : ℝ × ℝ, ¬ IsFreelyHomotopic c.curve fun _ => x) ∧
    ∀ γ', IsImmersedCurve γ' → IsFreelyHomotopic c.curve γ' →
      (selfIntersections c.curve).encard ≤ (selfIntersections γ').encard

/-- The decorated curve is periodic: its curve, up to regular homotopy, is a multiple `n · δ` with
`n ≥ 2` of an immersed curve `δ`. -/
def DecoratedCurve.IsPeriodic (c : DecoratedCurve) : Prop :=
  ∃ (δ : ℝ → ℝ × ℝ) (n : ℕ), 2 ≤ n ∧ IsImmersedCurve δ ∧
    IsRegularlyHomotopic c.curve fun t => δ (n * t)

/-- The decorated curves have regularly homotopic curves, one of them possibly reversed, and
conjugate automorphisms, one of them inverted when its curve is reversed. -/
def DecoratedCurve.IsIsomorphic (c c' : DecoratedCurve) : Prop :=
  ∃ e : (Fin c.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c'.rank → ZMod 2),
    (IsRegularlyHomotopic c.curve c'.curve ∧ ∀ v,
        e ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec v) =
          (c'.monodromy : Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)).mulVec (e v)) ∨
      (IsRegularlyHomotopic c.curve (fun t => c'.curve (-t)) ∧ ∀ v,
        e ((c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec v) =
          ((c'.monodromy⁻¹ : GL (Fin c'.rank) (ZMod 2)) :
            Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)).mulVec (e v))

/-- The automorphism of `m` copies of a local system with automorphism `A` in which once round
carries the copy `i` to the copy `i + 1` and the last copy to the first one by `A`. -/
def unwoundMonodromy {k : ℕ} (m : ℕ) (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) (ZMod 2) :=
  fun x y =>
    if (x.1 : ℕ) = y.1 + 1 then (1 : Matrix (Fin k) (Fin k) (ZMod 2)) x.2 y.2
    else if (x.1 : ℕ) = 0 ∧ (y.1 : ℕ) + 1 = m then A x.2 y.2 else 0

/-- The decorated curve `c'` unwinds `c`: the curve of `c` is regularly homotopic to that of `c'`
run round `m ≥ 2` times, and the local system of `c'` is `m` copies of that of `c`, permuted
cyclically with the automorphism of `c` on the last step. -/
def DecoratedCurve.IsUnwinding (c c' : DecoratedCurve) : Prop :=
  ∃ (m : ℕ) (e : (Fin m × Fin c.rank → ZMod 2) ≃ₗ[ZMod 2] (Fin c'.rank → ZMod 2)), 2 ≤ m ∧
    IsRegularlyHomotopic c.curve (fun t => c'.curve (m * t)) ∧
    ∀ v, e ((unwoundMonodromy m (c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2))).mulVec v) =
      (c'.monodromy : Matrix (Fin c'.rank) (Fin c'.rank) (ZMod 2)).mulVec (e v)

/-- The decorated curve `c` joins `c₁` and `c₂`: their curves are regularly homotopic to that of
`c`, and the local system of `c` is the direct sum of theirs. -/
def DecoratedCurve.IsJoin (c₁ c₂ c : DecoratedCurve) : Prop :=
  IsRegularlyHomotopic c₁.curve c.curve ∧ IsRegularlyHomotopic c₂.curve c.curve ∧
    ∃ e : ((Fin c₁.rank → ZMod 2) × (Fin c₂.rank → ZMod 2)) ≃ₗ[ZMod 2] (Fin c.rank → ZMod 2),
      ∀ u v, e ((c₁.monodromy : Matrix (Fin c₁.rank) (Fin c₁.rank) (ZMod 2)).mulVec u,
          (c₂.monodromy : Matrix (Fin c₂.rank) (Fin c₂.rank) (ZMod 2)).mulVec v) =
        (c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec (e (u, v))

/-- One step between unordered finite collections of decorated curves: a component is replaced by
an isomorphic one or unwound, or two components are joined. -/
def CollectionStep (S T : Multiset DecoratedCurve) : Prop :=
  ∃ U : Multiset DecoratedCurve,
    (∃ c c', (c.IsIsomorphic c' ∨ c.IsUnwinding c') ∧ S = c ::ₘ U ∧ T = c' ::ₘ U) ∨
      ∃ c₁ c₂ c, c₁.IsJoin c₂ c ∧ S = c₁ ::ₘ c₂ ::ₘ U ∧ T = c ::ₘ U

/-- The finite collections of decorated curves are equal up to regular homotopy and isomorphism of
local systems: the smallest equivalence relation of collections in which a component may be moved by
a regular homotopy or reversed, its automorphism conjugated and, on reversal, inverted, two
components on one curve are the curve with the direct sum, and a component that runs `m` times round
another curve is that curve with the unwound automorphism.  Reduced collections are equivalent
exactly when their components correspond, with regularly homotopic curves, possibly reversed, and
isomorphic local systems (`BorderedFloer.isEquivalent_iff_exists_equiv`), and every collection
without null-homotopic components is equivalent to a reduced one
(`BorderedFloer.exists_isReducedCollection_isEquivalent`).  Two single curves are compared as
collections with one component.

See more: hrw-bordered-floer-homology p.4 ; hrw-bordered-floer-homology p.51
Convention: collections are unordered; unwinding reads `homotopic to m times` as regularly homotopic, as curves are taken up to regular homotopy on that page: free homotopy would identify kinked with unkinked curves. -/
def DecoratedCurve.IsEquivalent (S T : Multiset DecoratedCurve) : Prop :=
  Relation.EqvGen CollectionStep S T

/-- A finite collection of decorated curves is reduced, or minimal: each underlying curve, an
unoriented curve up to regular homotopy, appears only once and no curve is periodic, that is, a
multiple of another up to regular homotopy.  Every collection without null-homotopic components is
equivalent to a reduced one, and to only one up to order and isomorphism of the components
(`BorderedFloer.exists_isReducedCollection_isEquivalent`); if its curves are pulled tight, there is
a reduced one of pulled tight curves (`BorderedFloer.exists_isReducedCollection_and_unique`).  For
pulled tight curves periodic is the same as having a proper power as free homotopy class
(`BorderedFloer.CurveUniqueness.isProperPower_of_isPeriodic`,
`BorderedFloer.CurvePosition.isPeriodic_of_isPulledTight`).  Such a collection can still hold curves
that are not pulled tight.  Pulled tight curves are regularly homotopic as soon as they are freely
homotopic (`BorderedFloer.CurvePosition.isRegularlyHomotopic_of_isPulledTight`), so for them no two
components are freely homotopic as unoriented curves.

See more: hrw-bordered-floer-homology p.51 ; hrw-bordered-floer-homology p.4
Convention: the collection is indexed by `Fin r` and may be empty; curves and multiples are compared up to regular homotopy, as curves are taken on that page and as in `DecoratedCurve.IsEquivalent`. -/
def IsReducedCollection {r : ℕ} (C : Fin r → DecoratedCurve) : Prop :=
  (∀ a, ¬ (C a).IsPeriodic) ∧
    Pairwise fun a b => ¬ IsRegularlyHomotopic (C a).curve (C b).curve ∧
      ¬ IsRegularlyHomotopic (C a).curve fun t => (C b).curve (-t)

/-- A lift to the plane of an orientation-preserving homeomorphism of the torus that fixes the
base point: a homeomorphism of the plane that fixes the origin and carries the translations of the
lattice to one another by an integer matrix of determinant one.  These are all such lifts
(`BorderedFloer.PuncturedTorus.isTorusChange_iff_homeomorphPreserves`), and every such homeomorphism
has one (`BorderedFloer.PuncturedTorus.exists_isTorusChange_homeomorphPreserves`).  Composed with a
parametrisation of the boundary of a manifold they give exactly the other parametrisations with the
same base point and orientation (`BorderedFloer.IsBorderedStructure.exists_isTorusChange_iff`).

See more: hrw-bordered-floer-homology p.11
Convention: a change of parametrisation is given with a lift to the plane. -/
def IsTorusChange (H : ℝ × ℝ ≃ₜ ℝ × ℝ) : Prop :=
  H 0 = 0 ∧ ∃ a b c d : ℤ, a * d - b * c = 1 ∧
    ∀ x i j, H (x + latticePoint (i, j)) = H x + latticePoint (a * i + b * j, c * i + d * j)

/-- The unit step in the direction `d`: down, left, up, right for `d = 0, 1, 2, 3`. -/
def stepVector (d : ZMod 4) : ℝ × ℝ :=
  if d = 0 then (0, -1) else if d = 1 then (-1, 0) else if d = 2 then (0, 1) else (1, 0)

/-- A cyclic word of unit steps is reduced when no step is followed by its opposite. -/
def IsReducedWord {k : ℕ} (w : Fin (k + 1) → ZMod 4) : Prop :=
  ∀ i, w (i + 1) ≠ w i + 2

/-- The vertices of the periodic path through centres of squares with the steps of the word. -/
def wordVertex {k : ℕ} (w : Fin (k + 1) → ZMod 4) (j : ℤ) : ℝ × ℝ :=
  (1 / 2, 1 / 2) + ((j / (k + 1 : ℤ) : ℤ) : ℝ) • ∑ i, stepVector (w i) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < j % (k + 1 : ℤ)),
      stepVector (w i)

/-- The closed curve through the centres of squares with the steps of the word, one period in a
unit of time. -/
def wordCurve {k : ℕ} (w : Fin (k + 1) → ZMod 4) (t : ℝ) : ℝ × ℝ :=
  wordVertex w ⌊(k + 1) * t⌋ + Int.fract ((k + 1) * t) •
    stepVector (w (Fin.ofNat (k + 1) (⌊(k + 1) * t⌋ % (k + 1 : ℤ)).toNat))

/-- The labels of the corners cut off by an arc of a square between the sides with the positions
`a` and `b` in the order right, bottom, left, top. -/
def cornerLabels (a b : ℕ) : Finset (ZMod 4) :=
  Finset.univ.filter fun c => a < c.val ∧ c.val ≤ b

/-- The coefficient given to the generators `(i, p)` and `(j, q)` of one decorated word by the
arcs: for the arc in the square entered by the step `i` and left by the next step, the arrow has
the puncture on its right, the Reeb element of the corners cut off, and the transport of the local
system along it, which is the monodromy or its inverse on the last arc and the identity on the
others. -/
def wordArrows {k n : ℕ} (w : Fin (k + 1) → ZMod 4) (Φ : GL (Fin n) (ZMod 2)) :
    Matrix (Fin (k + 1) × Fin n) (Fin (k + 1) × Fin n) TorusAlgebra :=
  fun x y => ∑ i : Fin (k + 1),
    if (w i + 3).val < (w (i + 1) + 1).val then
      if x.1 = i ∧ y.1 = i + 1 ∧
          (if i = Fin.last k then (Φ : Matrix (Fin n) (Fin n) (ZMod 2)) else 1) y.2 x.2 = 1 then
        TorusAlgebra.ρ (cornerLabels (w i + 3).val (w (i + 1) + 1).val)
      else 0
    else
      if x.1 = i + 1 ∧ y.1 = i ∧
          (if i = Fin.last k then ((Φ⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2))
            else 1) y.2 x.2 = 1 then
        TorusAlgebra.ρ (cornerLabels (w (i + 1) + 1).val (w i + 3).val)
      else 0

/-- The type D structure `N` is the one of the collection `C` of decorated curves in the
parametrisation that differs from the reference one by the lifted homeomorphism `H`, a change of
parametrisation of the torus. It is the sum of the structures that underlie the train tracks of the
components: parallel copies of a curve in minimal position, with crossover arrows from an elementary
factorisation of its local system (`BorderedFloer.isTypeDOfCurves_iff_parallelTrack`). Here it is
read from words: every component, carried back by the inverse of `H`, is freely homotopic to the
curve of a reduced cyclic word of steps, which has the fewest crossings with `α` and `β`
(`BorderedFloer.PuncturedTorus.isTypeDOfCurves_iff_encard_le`), the generators are the crossings
tensored with the local systems, in `ι₀` on `α` and in `ι₁` on `β`, the differential comes from the
arcs between consecutive crossings in the square cut open at the puncture, and `N` is homotopy
equivalent to this structure.

See more: hrw-bordered-floer-homology p.15 ; hrw-bordered-floer-homology p.13 ; hrw-bordered-floer-homology p.51
Convention: p.4 allows every parametrisation (α, β): here the images under H, a lattice-preserving change fixing the puncture, of the axes (identity: the marked torus of p.15). Corners are numbered 0 to 3 clockwise from the base point, upper right; arrows pass the puncture on their right. -/
def IsTypeDOfCurves {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) {r : ℕ}
    (C : Fin r → DecoratedCurve) (H : ℝ × ℝ ≃ₜ ℝ × ℝ) : Prop :=
  IsTorusChange H ∧
  ∃ (k : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4)
    (N' : TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (C c).rank))),
    (∀ c, IsReducedWord (w c) ∧
      IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c))) ∧
    (∀ x, N'.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1) ∧
    N'.δ = Matrix.blockDiagonal' (fun c => wordArrows (w c) (C c).monodromy) ∧
    N.IsHomotopyEquivalent N'

end BorderedFloer
