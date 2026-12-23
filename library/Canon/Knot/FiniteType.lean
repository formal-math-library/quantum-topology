/-
Singular links, their complete resolutions, and Vassiliev (finite type) invariants of links.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Vassiliev invariants of links

A singular link is an immersion of circles whose only self-intersections are finitely many
transversal double points.  Each double point can be removed in two ways, by pushing one of the two
branches through it slightly to either side of the other; removing all of them gives `2 ^ k`
links.  A link invariant with values in an abelian group is a Vassiliev invariant of order at most
`d` if its alternating sum over these links vanishes for every singular link with more than `d`
double points.

## Main definitions

* `Knot.SingularLink I M n k`: singular links with `n` components and `k` double points in the
  Hausdorff smooth manifold `M`.
* `Knot.Link.IsVassilievOfOrderLE`: Vassiliev invariants of order at most `d`.

## Auxiliary definitions

* `Knot.MarkedSingularLink I M n k`: singular links with `n` components and `k` double points in
  the Hausdorff smooth manifold `M`, with their double points numbered, as the signs of a complete
  resolution require.
* `Knot.MarkedSingularLink.IsUnfolding`: the smooth families of curves, with one parameter for each
  double point, that unfold a singular link.
* `Knot.MarkedSingularLink.IsUnsignedResolution`: the families of `2 ^ k` links found at the corners
  of an unfolding of a singular link with `k` double points.  The two ways of removing a double
  point are told apart by a truth value, and no orientation of the manifold is used to say which of
  them is the positive one; in Euclidean space the positive complete resolutions are those of
  `Knot.MarkedSingularLink.IsPositiveResolution`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-- Two parameter points `p = (i, s)` and `q = (j, t)` of a family of `n` circles `ℝ / 2πℤ` are the
same point of the circles: `i = j` and `s - t` is an integer multiple of `2π`. -/
def SameParam (p q : Fin n × ℝ) : Prop :=
  p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)

/-- The velocity at time `t` of a curve `γ : ℝ → M` in a manifold: the image of the unit vector of
the line under the differential of `γ` at `t`.  It is a vector of the model vector space `E`, the
tangent space of `M` at `γ t` read in the preferred chart at that point. -/
noncomputable def velocity (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

/-- `br` is a marking of the curves `γ` by `k` double points: two parameter points have the same
image exactly when they are the same point of the circles or the two preimages `br j true`,
`br j false` of some `j`; these `2k` preimages are pairwise distinct points of the circles; and
the two velocities at each of these pairs are linearly independent. -/
def IsMarking (I : ModelWithCorners ℝ E H) (γ : Fin n → ℝ → M)
    (br : Fin k → Bool → Fin n × ℝ) : Prop :=
  (∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (br j b) ∧ SameParam q (br j !b)) ∧
    (∀ j b j' b', SameParam (br j b) (br j' b') → j = j' ∧ b = b') ∧
    ∀ j, LinearIndependent ℝ
      ![velocity I (γ (br j true).1) (br j true).2, velocity I (γ (br j false).1) (br j false).2]

/-- A singular link with `n` components and `k` double points in a Hausdorff smooth manifold `M`
modelled on `I`: a smooth immersion of `n` circles `ℝ / 2πℤ` into `M` whose multiple points are
exactly `k` double points, each with two preimages, at which the two velocities are linearly
independent.  The immersion is proper: `M` may have a boundary, and since the circles have none,
the curves stay in the interior of `M`.  Without double points (`k = 0`) this is a link in the
interior of `M`.  The curves are the only datum: that the double points can be listed
(`Knot.IsMarking`) is a condition on them, and a singular link together with a choice of such a
list is a `Knot.MarkedSingularLink`.

That the charts of `M` are smoothly compatible and that `M` is Hausdorff belongs to the
structure: smoothness, the immersion condition and transversality are then the same in whichever
charts they are read, and the circles have closed images.  A charted space without these two
properties carries no singular link.

See more: cdm-vassiliev-book p.72
See more: cdm-vassiliev-book p.73
See more: ohtsuki-problems-invariants p.26
Convention: `k = 0` is allowed; `n` circles `ℝ / 2πℤ` mapped into the interior of any Hausdorff smooth manifold `M` generalise one circle in `ℝ³` or `S³`, where every point is interior; transversal: independent velocities; components with end points on the boundary are those of `Clasper.SingularLink`. -/
structure SingularLink (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (n k : ℕ) where
  /-- The charts of the ambient space are smoothly compatible: it is a smooth manifold. -/
  [isManifold : IsManifold I ∞ M]
  /-- The ambient space is Hausdorff. -/
  [t2Space : T2Space M]
  /-- The `i`-th component, as a periodic curve. -/
  toFun : Fin n → ℝ → M
  /-- Each component is a smooth curve. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (toFun i)
  /-- The differential of each component vanishes nowhere. -/
  mfderiv_ne_zero : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (toFun i) t ≠ 0
  /-- The immersion is proper: the closed curves do not meet the boundary of the ambient
  manifold. -/
  isInteriorPoint : ∀ i t, I.IsInteriorPoint (toFun i t)
  /-- The multiple points are exactly `k` transversal double points. -/
  exists_marking : ∃ br : Fin k → Bool → Fin n × ℝ, IsMarking I toFun br

/-- A singular link with its double points numbered, as they are when a complete resolution is
indexed by sequences of signs, and the two preimages of each of them named.  Two markings of one
singular link differ by a renumbering of the double points, exchanges of the two names at some of
them and whole turns of the parameters. -/
def MarkedSingularLink (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (n k : ℕ) :=
  Σ K : SingularLink I M n k, {br : Fin k → Bool → Fin n × ℝ // IsMarking I K.toFun br}

namespace MarkedSingularLink

/-- The `i`-th component of a marked singular link, as a periodic curve. -/
def toFun (K : MarkedSingularLink I M n k) : Fin n → ℝ → M :=
  K.1.toFun

/-- The two parameter points `branch j true` and `branch j false` of the circles that are mapped
to the `j`-th double point. -/
def branch (K : MarkedSingularLink I M n k) : Fin k → Bool → Fin n × ℝ :=
  K.2.1

theorem isManifold (K : MarkedSingularLink I M n k) : IsManifold I ∞ M := K.1.isManifold

theorem t2Space (K : MarkedSingularLink I M n k) : T2Space M := K.1.t2Space

/-- Each component is a smooth curve. -/
theorem contMDiff (K : MarkedSingularLink I M n k) :
    ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (K.toFun i) :=
  K.1.contMDiff

/-- The differential of each component vanishes nowhere. -/
theorem mfderiv_ne_zero (K : MarkedSingularLink I M n k) :
    ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (K.toFun i) t ≠ 0 :=
  K.1.mfderiv_ne_zero

/-- The components lie in the interior of the ambient manifold. -/
theorem isInteriorPoint (K : MarkedSingularLink I M n k) :
    ∀ i t, I.IsInteriorPoint (K.toFun i t) :=
  K.1.isInteriorPoint

/-- Two parameter points have the same image exactly when they are the same point of the circles
or the two preimages of one of the double points. -/
theorem eq_iff (K : MarkedSingularLink I M n k) : ∀ p q : Fin n × ℝ,
    K.toFun p.1 p.2 = K.toFun q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (K.branch j b) ∧ SameParam q (K.branch j !b) :=
  K.2.2.1

/-- The `2k` preimages of the double points are pairwise distinct points of the circles. -/
theorem branch_injective (K : MarkedSingularLink I M n k) :
    ∀ j b j' b', SameParam (K.branch j b) (K.branch j' b') → j = j' ∧ b = b' :=
  K.2.2.2.1

/-- The two branches through a double point have linearly independent velocities there. -/
theorem transversal (K : MarkedSingularLink I M n k) : ∀ j, LinearIndependent ℝ
    ![velocity I (K.toFun (K.branch j true).1) (K.branch j true).2,
      velocity I (K.toFun (K.branch j false).1) (K.branch j false).2] :=
  K.2.2.2.2

/-- A marked singular link from curves with a marking. -/
def mk [isManifold : IsManifold I ∞ M] [t2Space : T2Space M] (toFun : Fin n → ℝ → M)
    (branch : Fin k → Bool → Fin n × ℝ) (contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (toFun i))
    (mfderiv_ne_zero : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (toFun i) t ≠ 0)
    (isInteriorPoint : ∀ i t, I.IsInteriorPoint (toFun i t))
    (eq_iff : ∀ p q : Fin n × ℝ, toFun p.1 p.2 = toFun q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, SameParam p (branch j b) ∧ SameParam q (branch j !b))
    (branch_injective : ∀ j b j' b', SameParam (branch j b) (branch j' b') → j = j' ∧ b = b')
    (transversal : ∀ j, LinearIndependent ℝ
      ![velocity I (toFun (branch j true).1) (branch j true).2,
        velocity I (toFun (branch j false).1) (branch j false).2]) :
    MarkedSingularLink I M n k :=
  ⟨⟨toFun, contMDiff, mfderiv_ne_zero, isInteriorPoint, branch, eq_iff, branch_injective,
    transversal⟩,
    branch, eq_iff, branch_injective, transversal⟩

instance : CoeFun (MarkedSingularLink I M n k) (fun _ => Fin n → ℝ → M) := ⟨toFun⟩

/-- A family `F u` of closed curves, depending smoothly on `u ∈ ℝ ^ k`, unfolds the singular link
`K` with `k` double points if `F 0 = K`, every `F u` is an immersion, and the `j`-th coordinate
of `u` controls the `j`-th double point alone: two parameter points have the same image under
`F u` exactly when they are the same point of the circles or the two preimages of a double point
of `K` whose coordinate `u j` vanishes; and wherever `u j = 0` the two branches of `F u` through
the `j`-th double point, together with the velocity at which they separate as `u j` varies, are
linearly independent.  So the branches cross each other at nonzero speed as `u j` passes `0`, and
the `F u` with all `u j ≠ 0` are links. -/
def IsUnfolding (K : MarkedSingularLink I M n k) (F : (Fin k → ℝ) → Fin n → ℝ → M) : Prop :=
  (∀ i, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun x : (Fin k → ℝ) × ℝ => F x.1 i x.2) ∧
    (∀ i t, F 0 i t = K i t) ∧
    (∀ u i t, mfderiv 𝓘(ℝ, ℝ) I (F u i) t ≠ 0) ∧
    (∀ (u : Fin k → ℝ) (p q : Fin n × ℝ), F u p.1 p.2 = F u q.1 q.2 ↔
      SameParam p q ∨ ∃ j b, u j = 0 ∧ SameParam p (K.branch j b) ∧ SameParam q (K.branch j !b)) ∧
    ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → LinearIndependent ℝ
      ![velocity I (F u (K.branch j true).1) (K.branch j true).2,
        velocity I (F u (K.branch j false).1) (K.branch j false).2,
        velocity I (fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
          velocity I (fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2)
            0]

/-- A family `T` of `2 ^ k` links, indexed by the sequences `ε` of `k` truth values, consists of
the corners of an unfolding of the singular link `K` with `k` double points: there is a family of
curves unfolding `K` (`Knot.MarkedSingularLink.IsUnfolding`) whose member at the corner `u j = ± 1`,
with the sign `+` where `ε j` is true and `-` where it is false, is the link `T ε`.  Thus `T ε`
is `K` with the `j`-th double point replaced by a crossing, one of the two possible crossings if
`ε j` is true and the other one if `ε j` is false: the family is a complete resolution of `K`,
except that which of the two crossings is the one named true depends on the unfolding.  No
orientation of `M` is used, so the two are not told apart as the positive and the negative
crossing. -/
def IsUnsignedResolution (K : MarkedSingularLink I M n k)
    (T : (Fin k → Bool) → Link I M n) : Prop :=
  ∃ F : (Fin k → ℝ) → Fin n → ℝ → M,
    K.IsUnfolding F ∧ ∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t

end MarkedSingularLink

namespace Link

/-- The function `v` on links with `n` components in `M`, with values in an abelian group, is a
Vassiliev invariant (a finite type invariant) of order at most `d`: it takes the same value on
isotopic links, and for every singular link with more than `d` double points and every family
`T` of its `2 ^ k` resolutions (`Knot.MarkedSingularLink.IsUnsignedResolution`) the alternating sum
of the values `v (T ε)`, with the sign `(-1) ^ m` for a sequence `ε` with `m` entries false,
vanishes.  This sum is, up to sign, the value on the singular link of the extension of `v` by the
Vassiliev skein relation.

See more: cdm-vassiliev-book p.73
See more: ohtsuki-problems-invariants p.26
Convention: any number of components in any smooth manifold (sources: knots in `ℝ³` or `S³`); the two resolutions of a double point are named true and false, not positive and negative (no orientation of `M` is used): the alternating sum is the extension's value up to sign, so its vanishing is unaffected. -/
def IsVassilievOfOrderLE {A : Type*} [AddCommGroup A] (d : ℕ) (v : Link I M n → A) : Prop :=
  (∀ L L' : Link I M n, L.IsotopicB L' → v L = v L') ∧
    ∀ (k : ℕ) (K : MarkedSingularLink I M n k) (T : (Fin k → Bool) → Link I M n),
      d < k → K.IsUnsignedResolution T →
        ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0

end Link

end Knot
