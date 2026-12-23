/-
The Vassiliev–Goussarov filtration on links of a given pattern in an oriented 3-manifold, after
Habiro, Claspers and finite type invariants of links, §6.1.
-/
import Canon.Clasper.CurveSystem
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# The Vassiliev–Goussarov filtration and `V_k`-equivalence

Let `M` be an oriented `3`-manifold and fix a pattern: `a` arcs with prescribed end points on the
boundary and `c` circles.  A singular link is an immersion of this `1`-manifold whose only
singularities are finitely many transverse double points.  Each double point can be resolved into
a positive or a negative crossing, and the signed sum of the `2^k` resolutions of a singular link
with `k` double points is an element of the free abelian group on equivalence classes of links.
These elements, for the singular links homotopic to a given link `γ₀`, generate the `k`-th term
`J_k(γ₀)` of the Vassiliev–Goussarov filtration.

A singular link is presented here together with all its resolutions, as an *unfolding*: a smooth
family of curve systems over `ℝ^k` in which the `l`-th double point is present exactly on the
hyperplane `u l = 0` and is crossed transversally there; the members at the `2^k` points with
coordinates `±1` are the resolutions.  For systems of closed curves in a manifold without
boundary these families are the unfoldings of `Knot.MarkedSingularLink.IsUnfolding` in which the
frames at the double points are positively oriented; here arcs are allowed, and the orientation
of `M` decides which side of a hyperplane carries the positive crossing.  Every singular link in an
oriented `3`-manifold, with arcs or without, is the centre of such a family, and the members at the
points with coordinates `±1` are, up to equivalence, the links in which crossings have taken the
place of its double points (`Checks.DoublePoints.exists_isUnfolding_of_singularLink`).  The
filtration itself does not depend on the orientation: for the opposite orientation the two sides of
every hyperplane change places, and a signed sum only changes by the sign `(-1) ^ k`.  In Euclidean
`3`-space the generators of `J_k(γ₀)` are the signed sums over the positive complete resolutions
of `Knot.MarkedSingularLink.IsPositiveResolution`, and two links without arcs are `V_k`-equivalent
exactly when no Vassiliev invariant of order at most `k`, in the sense of
`Knot.Link.IsVassilievOfOrderLE`, tells them apart.

## Main definitions

* `Clasper.Link.vassilievFiltration.IsUnfolding o F A B`: the family `F` is a `k`-fold
  unfolding, with double points `A l ∼ B l`, positive towards `u l > 0`.
* `Clasper.Link.vassilievFiltration o γ₀ k`: the subgroup `J_k(γ₀)`.
* `Clasper.Link.VEquivalent o k γ γ'`: the links `γ` and `γ'` are `V_k`-equivalent.
-/

open scoped Manifold ContDiff
open Set Module

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c k : ℕ} {P : Fin a × Bool → M}

namespace Link

/-- A `k`-fold unfolding in the oriented `3`-manifold `M`: a singular link with `k` double points
together with all its resolutions.

`F u` is, for every `u : Fin k → ℝ`, a system of `a` arcs and `c` closed curves, depending
smoothly on `u` and the curve parameter together.  Every `F u` has nowhere vanishing velocity,
sits properly in `M` and has the end points of `F 0`.  Two points of the parametrising curves
have the same image under `F u` exactly when they are the same point or are the two points `A l`,
`B l` for some `l` with `u l = 0`.  Finally, where `u l = 0` the velocities of the two branches
at the `l`-th double point and the rate, with respect to `u l`, at which the branch through `A l`
moves away from the branch through `B l` form a positively oriented basis of the tangent space:
for `u l > 0` the double point has become a positive crossing and for `u l < 0` a negative one.

So `F 0` is a singular link with exactly `k` transverse double points, every `F u` with all
`u l ≠ 0` is a link, and the members at the points with coordinates `±1` are the resolutions of
`F 0`. -/
def vassilievFiltration.IsUnfolding (o : Manifold.Orientation I M)
    (F : (Fin k → ℝ) → CurveParam a c → M) (A B : Fin k → CurveParam a c) : Prop :=
  (∀ i : Fin a, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 1)) I ∞
    fun p : (Fin k → ℝ) × Icc (0 : ℝ) 1 => F p.1 (Sum.inl (i, p.2))) ∧
  (∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞
    fun p : (Fin k → ℝ) × ℝ => F p.1 (Sum.inr (j, p.2))) ∧
  ∀ u : Fin k → ℝ,
    (∀ x, velocity I (F u) x ≠ 0) ∧ IsProper I (F u) ∧
    (∀ i : Fin a, F u (Sum.inl (i, 0)) = F 0 (Sum.inl (i, 0)) ∧
      F u (Sum.inl (i, 1)) = F 0 (Sum.inl (i, 1))) ∧
    (∀ x y, F u x = F u y ↔ SameParam x y ∨ ∃ l, u l = 0 ∧
      ((SameParam x (A l) ∧ SameParam y (B l)) ∨ (SameParam x (B l) ∧ SameParam y (A l)))) ∧
    ∀ l, u l = 0 → IsPositiveFrame o (F u (A l))
      ![velocity I (F u) (A l), velocity I (F u) (B l), drift I F u l (A l) - drift I F u l (B l)]

/-- The `k`-th term `J_k(γ₀)` of the Vassiliev–Goussarov filtration for the links of the pattern
of `γ₀` in the oriented `3`-manifold `M`, as a subgroup of the free abelian group on the
equivalence classes of links of that pattern.

It is generated by the signed sums of the `2 ^ k` resolutions of the singular links with `k` double
points that are homotopic, relative to the end points, to `γ₀`: this is proved in
`Checks.DoublePoints.vassilievFiltration_eq_closure`, and
`Checks.DoublePoints.vassilievFiltration_eq_closure_crossings` writes a resolution out in balls
around the double points.  All signs have a resolution, unique up to equivalence
(`Checks.DoublePoints.equivalent_of_isResolution`).

In the definition a singular link comes with its resolutions: for every `k`-fold unfolding `F`
with `F 0` homotopic to `γ₀`, and links `R ε` that are the members of `F` at the points with
coordinates `1` where `ε` is true and `-1` where it is false, the generator is the sum of the
classes of the `R ε`, with the sign `-` if the number of negative crossings is odd.

See more: habiro-claspers p.46
See more: habiro-claspers p.47
Convention: outside dimension 3 the terms with k ≥ 1 are 0; a singular link comes with its resolutions, as a family crossing each double point transversally, positive where the tangents and the vector from the second to the first branch form a positive frame; the group is free on all classes of the pattern. -/
def vassilievFiltration (o : Manifold.Orientation I M) (γ₀ : Link I M P c) (k : ℕ) :
    AddSubgroup (FreeAbelianGroup (Quot (Equivalent (I := I) (M := M) (P := P) (c := c)))) :=
  AddSubgroup.closure {x | ∃ (F : (Fin k → ℝ) → CurveParam a c → M)
    (A B : Fin k → CurveParam a c) (R : (Fin k → Bool) → Link I M P c),
    vassilievFiltration.IsUnfolding o F A B ∧ CurveHomotopic (F 0) γ₀.curves ∧
    (∀ ε, (R ε).curves = F fun l => if ε l then 1 else -1) ∧
    x = ∑ ε : Fin k → Bool, (∏ l, if ε l then (1 : ℤ) else (-1)) •
      FreeAbelianGroup.of (Quot.mk _ (R ε))}

/-- Two links `γ`, `γ'` of the same pattern in the oriented `3`-manifold `M` are
`V_k`-equivalent: the difference of their classes lies in the term `J_{k+1}(γ)` of the
Vassiliev–Goussarov filtration.  If `γ` is homotopic to a base link `γ₀`, this says that the
difference lies in `J_{k+1}(γ₀)`, the subgroup generated by the signed sums of the resolutions of
the singular links with `k + 1` double points homotopic to `γ₀`
(`Checks.DoublePoints.vEquivalent_iff_sub_mem_closure`).  Equivalently, no additive invariant
vanishing on `J_{k+1}(γ)`, with values in any abelian group, tells them apart
(`Clasper.Link.vEquivalent_iff_forall_invariant`).

See more: habiro-claspers p.47
Convention: the filtration is based at `γ`; for `γ` homotopic to the base link `γ₀` of the source it is the filtration at `γ₀`, and links that are not homotopic are not `V_k`-equivalent. -/
def VEquivalent (o : Manifold.Orientation I M) (k : ℕ) (γ γ' : Link I M P c) : Prop :=
  FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
    vassilievFiltration o γ (k + 1)

end Link

end Clasper
