/-
The filtration of the free module on knots by a local move and the invariants of finite type for
the move, after Ohtsuki, Problems on invariants of knots and 3-manifolds.
-/
import Canon.Knot.LocalMove
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The filtration of a local move

Let `m` be a local move and `R` a commutative ring. A knot with `d` disjoint balls, in each of
which it appears as one side of `m`, gives `2 ^ d` knots, one for each set of balls in which the
move is made, and an alternating sum of their classes in the free module on knots. These sums
span the term `F_d` of the filtration of `m`; a linear form that vanishes on `F_{d + 1}` is an
invariant of finite type of degree `d` for `m`.

## Main definitions

* `Knot.LocalMove.filtration R m d`: the term `F_d`.
* `Knot.LocalMove.IsFiniteTypeOfDegree R m d v`: the linear form `v` is a finite type invariant of
  degree `d` for `m`.
-/

open Set
open scoped Manifold

namespace Knot.LocalMove

variable (R : Type*) [CommRing R] (m : LocalMove)

/-- The side of the move seen in a ball, the target if `b` is true and the source otherwise. -/
def side (b : Bool) : BallTangle m.center m.radius := bif b then m.target else m.source

/-- The knots `K S`, for the subsets `S` of `d` balls, are those made by the move from the knot
`K ∅`: the balls are disjoint copies of the ball of the move, placed by the maps `f i`; in the
`i`-th ball `K ∅` appears as the side `b i`, and `K S` as the same side for `i ∉ S` and as the
opposite side for `i ∈ S`; outside the balls all the knots are the same. -/
def IsMoveFamily {d : ℕ} (f : Fin d → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : Fin d → Bool)
    (K : Finset (Fin d) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop
        :=
  (∀ i, m.IsPlacement (f i)) ∧ Pairwise (fun i j => Disjoint (f i '' m.ball) (f j '' m.ball)) ∧
    (∀ S i, {q ∈ (K S).tangents | q.1 ∈ f i '' m.ball} =
      m.push (f i) (m.side (if i ∈ S then !b i else b i)).tangents) ∧
    ∀ S, {q ∈ (K S).tangents | ∀ i, q.1 ∉ f i '' m.ball} =
      {q ∈ (K ∅).tangents | ∀ i, q.1 ∉ f i '' m.ball}

/-- The term `F_d` of the filtration of the local move `m` on the free `R`-module with basis the
isotopy classes of oriented knots: the submodule spanned by the sums
`∑ S, (-1) ^ #S • [K S]` over the subsets `S` of `d` disjoint balls, in each of which a knot
appears as one side of `m`, where `K S` is the knot with the move made in the balls of `S`
(`Knot.LocalMove.IsMoveFamily`).

See more: ohtsuki-problems-invariants p.40
See more: ohtsuki-problems-invariants p.40
Convention: knots are parametrised knots in `ℝ³` up to smooth isotopy; a knot with balls counts only when the move made in every set of the balls leaves a knot, that is, one component. -/
noncomputable def filtration (d : ℕ) :
    Submodule R (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) :=
  Submodule.span R {x | ∃ (f : Fin d → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : Fin d → Bool)
    (K : Finset (Fin d) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
    m.IsMoveFamily f b K ∧
      x = ∑ S : Finset (Fin d), (-1 : ℤ) ^ S.card • Finsupp.single (Quot.mk _ (K S)) (1 : R)}

/-- A linear form `v` on the free `R`-module on the isotopy classes of oriented knots is a finite
type invariant of degree `d` for the local move `m` when it vanishes on every element of
`F_{d + 1}`.

See more: ohtsuki-problems-invariants p.40
See more: ohtsuki-problems-invariants p.40
Convention: degree `d` means degree at most `d`; knots are parametrised knots in `ℝ³` up to smooth isotopy. -/
def IsFiniteTypeOfDegree (d : ℕ)
    (v : (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) →ₗ[R] R) : Prop :=
  filtration R m (d + 1) ≤ LinearMap.ker v

end Knot.LocalMove
