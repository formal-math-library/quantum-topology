/-
The solvable filtration of knots, after Cochran, Orr and Teichner.
-/
import Canon.Knot.Framing
import Canon.Knot.Solvable.Lagrangian
import Canon.Knot.Sphere
import Canon.Manifold3.DehnSurgery
import Canon.TopManifold.FramedSurface

/-!
# Solvable knots

Let `M` be the zero surgery on a knot.  A solution of level `h`, a non-negative integer or
half-integer, is a compact spin 4-manifold `W` with boundary `M` and the first homology of `M`,
whose second homology is that of a hyperbolic form, in a way that is visible in coverings of `W`
deep in the derived series: there are a Lagrangian and duals in the coverings of order `n` for
`h = n`, and for `h = n.5` the Lagrangian lives one step higher.

The levels are counted in halves: the natural number `m` stands for `h = m / 2`.

## Main definitions

* `TopManifold.IsSolution m i`: the map `i : M → W` exhibits `W` as an `(m/2)`-solution for `M`.
* `Knot.IsSolvable m K`: the knot `K` is `(m/2)`-solvable.
* `TopManifold.surfaceDepth m s`, `TopManifold.MeetInPairs S`: surfaces that carry the Lagrangian
  and the duals of an `(m/2)`-solution, meeting as in a hyperbolic form.
-/

open CategoryTheory AlgebraicTopology Metric
open scoped Manifold

noncomputable section

namespace TopManifold

/-- The depth in the derived series asked of a surface of an `(m/2)`-solution: a surface of the
Lagrangian, indexed on the left, needs `⌈m/2⌉`, its dual, indexed on the right, `⌊m/2⌋`.  So the
two depths are `n` and `n` for `m = 2n`, and `n + 1` and `n` for `m = 2n + 1`.  In a compact
4-manifold with boundary `M` and the first homology of `M`, framed surfaces of these depths that
meet in pairs, as many as the rank of the second homology, make an `(m/2)`-solution
(`TopManifold.isSolution_of_meetInPairs`).

See more: cot-knot-concordance-whitney p.55
Convention: the level is counted in halves. -/
def surfaceDepth (m : ℕ) {ι : Type*} (s : ι ⊕ ι) : ℕ :=
  Sum.elim (fun _ => (m + 1) / 2) (fun _ => m / 2) s

/-- The family of subsets `S` of the space `W`, indexed by two copies of `ι`, **meets in pairs**:
the members indexed by `i` on the left and on the right meet transversely in exactly one point,
and all the other pairs of distinct members are disjoint.  Framed surfaces of the depths
`surfaceDepth m` that meet in pairs and carry a basis of the second homology are a Lagrangian with
duals (`TopManifold.isSolution_of_meetInPairs`).

See more: cot-knot-concordance-whitney p.55
Convention: this is the geometric form of a Lagrangian with duals. -/
def MeetInPairs {W : Type*} [TopologicalSpace W] {ι : Type*} (S : ι ⊕ ι → Set W) : Prop :=
  (∀ i, MeetOnceTransversely (S (.inl i)) (S (.inr i))) ∧
    ∀ s t : ι ⊕ ι, s ≠ t → s.swap ≠ t → Disjoint (S s) (S t)

/-- The map `i : M → W` exhibits the space `W` as an **`(m/2)`-solution** for the space `M`: it is
the inclusion of the boundary of an `H₁`-bordism `W`, and `W` contains an `(a)`-Lagrangian with
`(b)`-duals, where `a` is `m/2` rounded up and `b` is `m/2` rounded down.

So an `(n)`-solution, for `m = 2n`, contains two dual `(n)`-Lagrangians, and an `(n.5)`-solution,
for `m = 2n + 1`, an `(n+1)`-Lagrangian and a dual `(n)`-Lagrangian, and these make an `H₁`-bordism
a solution: `TopManifold.isSolution_iff_dualLagrangians`.

See more: cot-knot-concordance-whitney p.55
See more: cot-knot-concordance-whitney p.58
See more: cot-knot-concordance-whitney p.7
Convention: levels count halves; that `M` is non-empty and connected is a property of the zero surgery, not asked again. -/
def IsSolution (m : ℕ) {M W : Type} [TopologicalSpace M] [TopologicalSpace W] (i : C(M, W)) :
    Prop :=
  ∃ h : IsH1Bordism i, HasLagrangianWithDuals ((m + 1) / 2) (m / 2) h

end TopManifold

namespace Knot

/-- The knot `K` of the 3-sphere is **`(m/2)`-solvable**: the zero surgery `M_K`, the Dehn surgery
with coefficient `0/1` along a zero-framed tube of `K`, has an `(m/2)`-solution.  So
`IsSolvable (2 * n) K` says that `K` is `(n)`-solvable and `IsSolvable (2 * n + 1) K` that it is
`(n.5)`-solvable.  It does not matter which such surgery is taken (`Knot.isSolvable_iff_forall`):
any two are homeomorphic (`Knot.Tube.nonempty_homeomorph_of_isZeroFramed`).

See more: cot-knot-concordance-whitney p.7
See more: livingston-survey-knot-concordance p.16
See more: chl-knot-concordance-higher p.21
Convention: the level is counted in halves, `m` standing for `m/2`, so that all levels form one family; the zero surgery is a space, fixed up to homeomorphism. -/
def IsSolvable (m : ℕ) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (T : Tube K) (M : Type) (_ : TopologicalSpace M) (W : Type) (_ : TopologicalSpace W)
    (i : C(M, W)),
    T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧
      TopManifold.IsSolution m i

end Knot
