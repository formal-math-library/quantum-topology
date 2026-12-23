/-
Peripheral systems of tame links in the 3-sphere and Milnor's numbers μ(I) with their
indeterminacy Δ(I).
-/
import Canon.Knot.PositiveTube
import Canon.GroupTheory.MagnusExpansion
import Mathlib.Algebra.Group.Opposite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.Data.List.Rotate

/-!
# Milnor's numbers of a link and their indeterminacy

A link with `m` components in the 3-sphere is given by `m` closed curves `L i : ℝ → S³` of period
`2π`, so that tame and smooth links are treated alike.  The group of the link is the fundamental
group of the complement of the union of the curves.  A peripheral system consists of a meridian
and a preferred longitude of every component, carried to one base point by one path for each
component.  Modulo any term of the lower central series each longitude is a word in the
meridians, and the coefficients of the Magnus expansions of these words are Milnor's numbers
`μ(I)`.  They depend on the choices; `Δ(I)` is the greatest common divisor of the numbers of the
indices got from `I` by deleting entries and rotating.

## Main definitions

* `Knot.IsPeripheralSystem L mer lon`: based meridians and preferred longitudes of all components.
* `Knot.IsMilnorWords L q w`: the words `w j` represent the longitudes of some peripheral system
  modulo the `q`-th term of the lower central series.
* `Knot.milnorMu w I`: the number `μ(I)` of a family of words.
* `Knot.milnorDelta w I`: the number `Δ(I)` of a family of words.
-/

open Metric

namespace Knot

variable {m : ℕ}

/-- The boundary torus of a tube of the `i`-th curve whose image misses all other curves, as a
continuous map into the complement of all the curves. -/
noncomputable def IsTube.linkTorus
    {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {i : Fin m}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube (Set.range (L i)) ν) (hd : ∀ j, j ≠ i → Disjoint (Set.range ν) (Set.range (L j))) :
    C(Circle × Circle, ↥(⋃ j, Set.range (L j))ᶜ) where
  toFun p := ⟨ν (torusInclusion p), fun hp => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
    by_cases hji : j = i
    · exact h.torus_notMem p (hji ▸ hj)
    · exact Set.disjoint_left.1 (hd j hji) ⟨_, rfl⟩ hj⟩
  continuous_toFun := (h.1.continuous.comp torusInclusion.continuous).subtype_mk _

/-- A peripheral system of the link `L`, an ordered family of `m` closed curves in the 3-sphere:
elements `mer i` and `lon i` of the group of the link at a base point `x`, one pair for each
component.  For each `i` there is an orientation-preserving closed tubular neighbourhood of the
`i`-th component that misses the other components, whose core runs in the direction of the
component and whose parallel is null-homologous in the complement of that component, and one
path from a point of its boundary torus to `x`; this path carries the meridian of the tube, which
has linking number `+1` with the component, to `mer i` and the parallel, which has linking number
`0` with it and runs in its direction, to `lon i`.  Nothing else is asked: the paths for
different components are independent of each other.

See more: meilhan-linking-number-milnor p.4
Convention: the components are closed curves of period 2π oriented by the parameter; the sphere is oriented as the boundary of the unit ball of ℝ⁴, as for `Knot.IsPositiveTube`; meridian and longitude of a component share one path to the base point. -/
def IsPeripheralSystem (L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : ↥(⋃ j, Set.range (L j))ᶜ}
    (mer lon : Fin m → FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x) : Prop :=
  ∀ i, ∃ (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsPositiveTube (Set.range (L i)) ν)
    (hd : ∀ j, j ≠ i → Disjoint (Set.range ν) (Set.range (L j))) (θ : ℝ ≃o ℝ)
    (γ : Path (h.isTube.linkTorus hd (1, 1)) x),
    (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      (∀ t, L i t = ν (Circle.exp (θ t), ⟨0, mem_closedBall_self zero_le_one⟩)) ∧
      Abelianization.of (h.isTube.parallel (1, 1)) = 1 ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (h.isTube.linkTorus hd) (1, 1)
            (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1))))) = mer i ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (h.isTube.linkTorus hd) (1, 1)
            (FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1))))) = lon i

/-- Words of the longitudes of the link `L` modulo `G_q`, where `G` is the group of the link and
`G_1 = G`, `G_{q+1} = [G, G_q]`: for some base point and some peripheral system there, every
word `w j` in the free group on `x_1, …, x_m` goes to the class of the `j`-th longitude modulo
`G_q` when each `x_i` is replaced by the `i`-th meridian and the word is read from left to right.
These are the data from which Milnor's numbers of length at most `q` are computed.

See more: meilhan-linking-number-milnor p.4
Convention: `G_q` is Mathlib's term of index `q - 1` of the lower central series, so `q = 0` asks as little as `q = 1`; a product of loops runs along its left factor first, which is the product of the opposite of Mathlib's fundamental group, so the word is evaluated there. -/
def IsMilnorWords (L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (q : ℕ)
    (w : Fin m → FreeGroup (Fin m)) : Prop :=
  ∃ (x : ↥(⋃ j, Set.range (L j))ᶜ)
    (mer lon : Fin m → FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x),
    IsPeripheralSystem L mer lon ∧
      ∀ j, (FreeGroup.lift (fun i => MulOpposite.op (mer i)) (w j)).unop⁻¹ * lon j ∈
        (⊤ : Subgroup (FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x)).lowerCentralSeries (q - 1)

/-- Milnor's number `μ(I)` of a family of words: for `I = i₁ ⋯ i_s j` with `s ≥ 1`, the
coefficient of the monomial `X_{i₁} ⋯ X_{i_s}` in the Magnus expansion of the word `w j`, the
series got from the word by `x_i ↦ 1 + X_i`, `x_i⁻¹ ↦ 1 - X_i + X_i² - ⋯`.

See more: meilhan-linking-number-milnor p.5
Convention: for a sequence of fewer than two indices the value is `0`, as the source sets for length one; any index type is allowed. -/
noncomputable def milnorMu {ι : Type*} (w : ι → FreeGroup ι) (I : List ι) : ℤ :=
  if h : 2 ≤ I.length then
    (FreeAlgebra.basisFreeMonoid ℤ ι).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℤ ι) (I.length - 1)
        (FreeGroup.magnus ℤ ι (w (I.getLast (by rintro rfl; simp at h))) :
          GradedCompletion (FreeAlgebra.gradedPart ℤ ι)))
      (FreeMonoid.ofList I.dropLast)
  else 0

/-- The indeterminacy `Δ(I)` of Milnor's number `μ(I)`: the nonnegative greatest common divisor
of the numbers `μ(J)` of the same words, for all sequences `J` of length at least two that are
got from `I` by deleting one or more entries, keeping the order, and then permuting cyclically.

See more: meilhan-linking-number-milnor p.5
Convention: sequences of length one are left out, their number being zero by convention; the greatest common divisor of no numbers, or of zeros only, is zero. -/
noncomputable def milnorDelta {ι : Type*} (w : ι → FreeGroup ι) (I : List ι) : ℕ :=
  (((I.sublists.filter fun J => 2 ≤ J.length ∧ J.length < I.length).flatMap
    List.cyclicPermutations).map fun J => (milnorMu w J).natAbs).foldr Nat.gcd 0

end Knot
